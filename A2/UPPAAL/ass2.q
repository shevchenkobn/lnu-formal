//This file was generated from (Commercial) UPPAAL 4.0.15 rev. CB6BB307F6F681CB, November 2019

/*
There is no deadlock.
*/
A[] not deadlock

/*
There is no collision.
*/
A[] forall (i : int[0,padCount - 1]) map[i].lane >= 0

/*
A container will be finally transported and delivered.
*/
!uavIsEmpty(uavs[uavA.uavIndex]) --> uavIsEmpty(uavs[uavA.uavIndex])

/*
While a UAV transports a container to the destination Y, it may pass the point Z.
*/
E<> (!uavIsEmpty(uavs[uavA.uavIndex]) && uavs[uavA.uavIndex].currentState == uavMoving && rpI(uavs[uavA.uavIndex].padIndex).type == rtZ) --> rpI(uavs[uavA.uavIndex].padIndex).type == rtY && uavs[uavA.uavIndex].currentState == uavUnloading

/*
A UAV always delivers the container and returns back to the starting point.
*/
!uavIsEmpty(uavs[uavA.uavIndex]) --> uavIsEmpty(uavs[uavA.uavIndex])
